import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.warning-only', 'a11y.mode-independent'],
	description: 'A component with accessibility warnings compiles, renders and updates as written in client, server and hydrate modes',
	kind: 'runtime',
	warnings: ['a11y_click_events_have_key_events', 'a11y_missing_attribute', 'a11y_missing_content', 'a11y_no_static_element_interactions'],
	html: '<img src="a.png" /><div>0</div><h1></h1>',
	async test({ assert, target, flushSync }) {
		const [div] = target.querySelectorAll('div');
		div.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<img src="a.png" /><div>1</div><h1></h1>');
	}
});
