<script>
	import { untrack } from 'svelte';
	let a = $state(1);
	let b = $state(10);
	let d = $derived(a + untrack(() => b));
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<output>{d}</output>
