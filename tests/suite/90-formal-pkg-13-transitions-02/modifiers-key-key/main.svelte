<script>
	import View from './View.svelte';

	let a = $state([1]);
	let b = $state([1]);
</script>

<button onclick={() => (b = [2])}>b = [2]</button>
<button onclick={() => (b = [1])}>b = [1]</button>
<button onclick={() => (a = [2])}>a = [2]</button>
<button onclick={() => (a = [1])}>a = [1]</button>

<output><View {a} {b} /></output>
