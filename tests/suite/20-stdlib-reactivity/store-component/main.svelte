<script>
	import { writable, derived, fromStore, toStore } from 'svelte/store';

	const count = writable(1);
	const doubled = derived(count, (c) => c * 2);
	const fromDoubled = fromStore(doubled);
	let local = $state(10);
	const localStore = toStore(() => local, (v) => (local = v));
</script>

<button onclick={() => count.update((c) => c + 1)}>inc</button>
<button onclick={() => localStore.update((v) => v + 1)}>local</button>
<output>{fromDoubled.current} {local}</output>
