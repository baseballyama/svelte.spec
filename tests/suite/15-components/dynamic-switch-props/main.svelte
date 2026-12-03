<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let Current = $state(A);
	let label = $state('x');
</script>

<button onclick={() => (label += '!')}>rename</button>
<button onclick={() => (Current = Current === A ? B : A)}>swap</button>
<Current {label} />
