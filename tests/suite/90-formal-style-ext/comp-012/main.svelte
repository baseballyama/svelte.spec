<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><b class="a">t</b><Child><b class="a">t</b>{#if off}<div><p>t</p><span class="b">t</span></div>{/if}<div>t</div></Child>{#if on}<b>t</b>{#each [1,2] as _}{#key on}<section class="a">t</section><b class="b">t</b>{/key}{:else}<span>t</span>{/each}{/if}<i class="probe"></i>

<style>
	div + .a ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
