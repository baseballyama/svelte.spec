<svelte:options customElement={{ tag: 'ce-f-p1905-host-exports-legacy', props: {  } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let a = 1;
	export const label = "l";
	export function assign(name, value) {
		if (name === 'a') a = value;
	}
</script>

<p>{'a=' + show(a)}</p>
