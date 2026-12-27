<script>
	import Child from './Child.svelte';
	let a = 'a';
</script>

<Child><p slot="y">y{a}</p><svelte:fragment slot="X">upper</svelte:fragment><b slot="x">x{a}</b></Child><button onclick={() => { a = 'b' }}>x</button>
