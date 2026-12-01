<script>
	import Imm from './Imm.svelte';
	import Mut from './Mut.svelte';
	let obj = { n: 0 };
</script>

<Imm {obj} /><Mut {obj} />
<button on:click={() => (obj.n += 1)}>mutate</button>
<button on:click={() => (obj = { ...obj })}>copy</button>
