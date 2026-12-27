<script module>
	import { mount, flushSync, unmount } from 'svelte';
	import Checkbox from './Checkbox.svelte';
	import Key from './Key.svelte';
	import Render from './Render.svelte';
	import Store from './Store.svelte';
	import This from './This.svelte';
	import Plain from './Plain.svelte';
	export { s };
</script>
<script>
	import { globals } from './values.js';
	const show = (C, props) => (target) => {
		const app = mount(C, { target, props });
		flushSync();
		unmount(app);
	};
	/** An operation for each error code. */
	const operations = {
		bind_invalid_checkbox_value: show(Checkbox),
		component_api_changed: (target) => {
			const app = mount(Plain, { target });
			try {
				app.$set({});
			} finally {
				unmount(app);
			}
		},
		component_api_invalid_new: (target) => new Plain({ target }),
		each_key_volatile: show(Key),
		invalid_snippet: show(Render),
		invalid_snippet_arguments: () => s(),
		snippet_without_render_tag: () => `${s}`,
		store_invalid_shape: show(Store),
		svelte_element_invalid_this_value: show(This)
	};
	export const api = { operations, globals };
	$inspect('inspected');
</script>
{#snippet s()}x{/snippet}
