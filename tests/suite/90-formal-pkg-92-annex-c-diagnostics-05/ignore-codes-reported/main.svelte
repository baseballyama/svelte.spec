<script>
	let { x, tag, C, f } = $props();
</script>

<!-- svelte-ignore a11y_hidden --><img src="a">
<!-- svelte-ignore a11y_accesskey -->
<p accesskey="a" tabindex="5"></p>
<!-- svelte-ignore a11y_misplaced_scope -->
<svelte:element this={tag} accesskey="a"></svelte:element>
<p accesskey={/* svelte-ignore a11y_accesskey */ x}></p>
<p onmouseover={/* svelte-ignore a11y_mouse_events_have_key_events, a11y_no_static_element_interactions */ f}></p>
