<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><Child>{#each [1,2] as _}<i>t</i>t{:else}{#each [1,2] as _}<p class="b">t</p>t{:else}<section class="b">t</section>{/each}{/each}<section class="b">t</section>{#each [1,2] as _}{#if on}<p class="a">t</p>{/if}{/each}<b slot="x">t</b></Child><div>t</div><i class="probe"></i>

<style>
	p ~ .a {
		border-top-style: dotted;
	}
	p + i + i {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
