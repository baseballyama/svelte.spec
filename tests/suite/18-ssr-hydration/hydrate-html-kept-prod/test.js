import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.html.kept', 'hydrate.html.no-warning', 'hydrate.html.update'],
	description: 'In production mode, a differing {@html} value keeps the server content without a warning (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document, warnings, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d, props: { value: '<i>b</i>' } });
		flushSync();
		assert.htmlEqual(d.querySelector('div').innerHTML, '<b>a</b>');
		assert.deepEqual(warnings, []);
		d.querySelector('button').click();
		flushSync();
		assert.htmlEqual(d.querySelector('div').innerHTML, '<u>c</u>');
		await unmount(exports);
		d.remove();
	}
});
