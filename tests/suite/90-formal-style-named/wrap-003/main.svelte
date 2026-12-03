<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i class="c">t</i>t<p class="a">t</p><Child>{#if off}{#each [1,2] as _}t{:else}t{/each}{/if}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	i ~ b + .c {
		border-top-style: dotted;
	}
	b ~ .c + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
