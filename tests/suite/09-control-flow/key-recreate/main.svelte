<script>
	import Child from './Child.svelte';

	let n = $state(1);
	let other = $state(0);
</script>

<button onclick={() => n++}>key</button>
<button onclick={() => other++}>other</button>
<output>{#key n}<Child value={n + other} />{/key}</output>
