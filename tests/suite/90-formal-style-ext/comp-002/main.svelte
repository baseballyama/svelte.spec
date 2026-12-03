<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><section class="b">{#if on}<span class="b">t</span>{/if}{#each [1] as _}tt{/each}<span>t</span></section><b class="b">t</b><span>t</span></Child><Child>{#if on}<section class="a">t</section>{:else}<div class="b"><span>t</span>t<div>t</div></div>{/if}<section class="b">t</section>{#if off}{#if on}t{/if}{/if}</Child><Child><p>t</p></Child><div class="b">t</div><i class="probe"></i>

<style>
	span ~ section + section {
		border-top-style: dotted;
	}
	.b ~ .a + .b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
