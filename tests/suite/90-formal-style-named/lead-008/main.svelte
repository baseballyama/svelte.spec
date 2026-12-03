<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i class="a">t</i><p class="c">t</p><Child>{#each [] as _}t{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	:global(main) .a + .c {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
