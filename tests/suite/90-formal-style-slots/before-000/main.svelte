<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [] as _}{#if on}t<span>t</span>{/if}{:else}{#each [] as _}<section class="a">t</section>{/each}{/each}t<b slot="x">t</b></Child><i>t</i><i class="probe"></i>

<style>
	b + i {
		border-top-style: dotted;
	}
	b + i {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
