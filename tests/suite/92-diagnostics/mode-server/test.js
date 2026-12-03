import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mode-independent'],
	description: 'The accessibility warnings are reported when the component is compiled for the server (server mode only, so the warnings of the server compilation are compared)',
	kind: 'runtime',
	modes: ['server'],
	warnings: ['a11y_click_events_have_key_events', 'a11y_missing_attribute', 'a11y_missing_content', 'a11y_no_static_element_interactions'],
	html: '<img src="a.png" /><div>0</div><h1></h1>'
});
