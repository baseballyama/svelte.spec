<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let C = $state(A);
	let v = $state('x');
	let inst = $state();
	let v2 = $state('y');
	let inst2 = $state();
</script>

<C bind:v bind:this={inst} />
<svelte:component this={C} bind:v={v2} bind:this={inst2} />
<button class="switch" onclick={() => (C = B)}>switch</button>
<output>{v} {inst?.name} {v2} {inst2?.name}</output>
