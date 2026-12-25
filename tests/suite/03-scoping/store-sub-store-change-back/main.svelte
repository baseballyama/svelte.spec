<script>
	import { writable } from 'svelte/store';

	const a = writable(1);
	const b = writable(2);
	let s = $state.raw(a);

	function swap() {
		s = b;
		s = a;
	}
</script>

<button onclick={swap}>swap</button>
<button onclick={() => a.set(5)}>set</button>
<p>{$s}</p>
