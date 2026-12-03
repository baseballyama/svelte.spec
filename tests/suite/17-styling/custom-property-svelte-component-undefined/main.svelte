<script>
	import A from './A.svelte';
	import B from './B.svelte';
	/** @type {typeof A | undefined} */
	let C = $state(A);
</script>

<button onclick={() => (C = B)}>b</button>
<button onclick={() => (C = undefined)}>none</button>
<button onclick={() => (C = A)}>a</button>
<section><svelte:component this={C} --color="red" /></section>
