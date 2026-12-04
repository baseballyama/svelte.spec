<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1,2] as _}{#each [1,2] as _}t{/each}t{/each}<p class="c" slot="x">t</p></Child><i>t</i><i class="probe"></i>

<style>
	i :root {
		border-top-style: dotted;
	}
	.a :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
