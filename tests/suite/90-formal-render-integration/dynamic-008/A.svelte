<script>
	import { onDestroy } from 'svelte';
	import { counter } from './counter.js';
	let { v } = $props();
	export const id = counter.next++;
	console.log('create ' + id + ' A ' + v);
	let node;
	onDestroy(() => console.log('destroy ' + id + (node.isConnected ? ' in' : ' out')));
</script>

<p data-id={id} use:keep={(n) => (node = n)}>A</p>

<script module>
	const keep = (n, f) => f(n);
</script>
