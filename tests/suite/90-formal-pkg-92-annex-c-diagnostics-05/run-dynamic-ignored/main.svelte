<script>
	const H = (label) => () => label;
	let tag = $state('i');
	let n = $state(1);
	export function next() {
		tag = 'b';
		n = 2;
	}
</script>

<!-- svelte-ignore a11y_accesskey, a11y_unknown_role -->
<svelte:element this={tag} accesskey="a" role="foo">{n}</svelte:element>
<!-- svelte-ignore a11y_click_events_have_key_events, a11y_no_static_element_interactions -->
<div onclick={H('a')}>{n}</div>
<!-- svelte-ignore a11y_consider_explicit_label --><button title={null}></button>
