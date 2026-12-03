<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>t</Child><p>t</p>{#key on}<section>t</section>{#if on}<p class="b">t</p>{:else}<b class="b">t</b>{#key on}<span class="b">t</span>t{/key}{/if}{/key}<i class="probe"></i>

<style>
	p + section + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
