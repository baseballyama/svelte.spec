<svelte:options customElement={{ tag: 'ce-f-p1905-host-exports', props: {  } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let { a = 1 } = $props();
	let total_value = $state.raw(5);
	export { total_value as total };
	export { a as same };
	export const label = "l";
	$effect(() => console.log('0 ' + 'a=' + show(a)));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'total') total_value = value;
	}
</script>

<p>{'a=' + show(a)}</p>
