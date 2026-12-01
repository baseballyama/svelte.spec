import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.text.repair'],
	description: 'Hydration repairs text whose server value is empty and whose client value is not, and text whose client value is null while the server rendered text, at the top level and inside an element, without a warning (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	props: { a: '', b: 's' },
	html: '<p></p><hr />s<p>s</p>',
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const [p1, p2] = d.querySelectorAll('p');
		const hr = d.querySelector('hr');
		const exports = hydrate(Self, { target: d, props: { a: 'x', b: null } });
		flushSync();
		assert.htmlEqual(d.innerHTML, 'x<p>x</p><hr /><p></p>');
		const [q1, q2] = d.querySelectorAll('p');
		assert.equal(q1, p1);
		assert.equal(q2, p2);
		assert.equal(d.querySelector('hr'), hr);
		assert.deepEqual(warnings, []);
		await unmount(exports);
		d.remove();
	}
});
