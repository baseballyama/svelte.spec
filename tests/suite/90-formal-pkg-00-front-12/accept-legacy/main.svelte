<script>
	import { writable } from 'svelte/store';
	export let a = 1;
	const s = writable(0);
	let n;
	$: n = a * 2;
	$: ({ q } = { q: n });
	let q;
	$s += 1;
</script>

<button on:click|preventDefault={() => (a += 1)} on:keydown>{a}{$s}{q}</button>
<slot name="x" {n}>text</slot>
<i>{$$props.b}{$$restProps.c}{$$slots.x}</i>
