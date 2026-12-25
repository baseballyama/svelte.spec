<script>
	import { x } from './x.js';
	import Foo from './Foo.svelte';
	const a = $state(1);
	let o = $state({});
</script>

<input bind:value={() => 1, () => (a = 2)} />
