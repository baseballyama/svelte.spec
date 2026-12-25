<script>
	import { untrack } from 'svelte';

	let count = $state(0);
	let writes = $state(0);
	const object = $state({ a: 1 });

	const derived = $derived.by(() => {
		untrack(() => delete object.a);
		return count;
	});

	function condition() {
		untrack(() => (writes = count + 1));
		return true;
	}

	function text() {
		untrack(() => (object.b = count));
		return 'text';
	}

	$effect(() => {});
</script>

<button onclick={() => count++}>inc</button>
{#if condition()}<p>{derived} {text()}</p>{/if}
<button onclick={() => console.log(writes, 'a' in object, object.b)}>log</button>
