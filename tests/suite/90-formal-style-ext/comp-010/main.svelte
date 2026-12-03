<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><span>t</span>{#if on}{#each [1,2] as _}t{:else}<div class="a">t</div>{/each}{/if}{#each [] as _}<span class="a">t</span>{/each}</Child><section>t</section><section><p class="b">t</p><section class="a">t</section></section><b class="b">t</b><i class="probe"></i>

<style>
	section + p + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
