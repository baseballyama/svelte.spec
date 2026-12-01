<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let Current = $state(A);
</script>

<button onclick={() => (Current = Current === A ? B : A)}>swap</button>
<button onclick={() => (Current = null)}>clear</button>
<button onclick={() => (Current = undefined)}>undefine</button>
<Current />
