import { defineTest } from '#harness';

const values = [true, undefined, null, 0, '', NaN];

export default defineTest({
	spec: ['api.hydrate.no-output', 'api.hydrate.mismatch-recover', 'hydrate.mismatch.warning'],
	description: 'hydrate recovers whenever recover is not false, including when it is true or a falsy value other than false (undefined, null, 0, the empty string, NaN): on an empty target (no server output) and on a hydration mismatch (a crafted trailing node), the target is emptied and the component mounted (hydrate only: tests crafted targets)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: values.map(() => 'hydration_mismatch'),
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const i = target.innerHTML.lastIndexOf('</button>') + '</button>'.length;
		const mismatch = target.innerHTML.slice(0, i) + '<i>x</i>' + target.innerHTML.slice(i);
		for (const recover of values) {
			for (const html of ['', mismatch]) {
				const d = document.createElement('div');
				d.innerHTML = html;
				document.body.appendChild(d);
				const exports = hydrate(Self, { target: d, recover });
				flushSync();
				assert.htmlEqual(d.innerHTML, '<p class="a">L</p> <button>0</button>', `recover: ${String(recover)}`);
				assert.equal(d.querySelector('i'), null);
				assert.equal(exports.paragraph(), d.querySelector('p'));
				d.querySelector('button').click();
				flushSync();
				assert.htmlEqual(d.innerHTML, '<p class="a">L</p> <button>1</button>');
				await unmount(exports);
				d.remove();
			}
		}
	}
});
