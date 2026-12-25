<script>
	import { writable } from "svelte/store";
	const derived = writable((x) => x);
	const f = async () => $derived(await Promise.resolve(1));
	f();
</script>

<p>x</p>
