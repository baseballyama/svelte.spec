<script>
	import { writable } from 'svelte/store';
	let s = $state(null);
	let u = undefined;
</script>

<button onclick={() => (s = writable(5))}>set</button>
<p>{String($s)} {String($u)}</p>
