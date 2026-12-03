<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="a">t</p>{#if off}{#each [1,2] as _}t{:else}<section class="b">t</section>{/each}<p>t</p>{/if}</Child><span class="a">t</span><Child><p class="a">t</p><section class="b">t</section>t</Child><i class="probe"></i>

<style>
	p + .a + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
