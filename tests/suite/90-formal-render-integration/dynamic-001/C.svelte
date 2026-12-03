<script>
	import { onDestroy } from 'svelte';
	import { counter } from './counter.js';
	let { v } = $props();
	export const id = counter.next++;
	console.log('create ' + id + ' C ' + v);
	let node;
	onDestroy(() => console.log('destroy ' + id + (node.isConnected ? ' in' : ' out')));
	const fade = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
</script>

<p data-id={id} use:keep={(n) => (node = n)} out:fade>C</p>

<script module>
	const keep = (n, f) => f(n);
</script>
