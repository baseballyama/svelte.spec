<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}{#if on}<p class="b"><span>t</span><span class="b">t</span></p>{/if}<Child><em><span>t</span></em></Child>{:else}<span>t</span>{/each}{#if off}<p>t</p><b class="a c" id="x"><b><span>t</span><b>t</b></b><span class="a c"><b>t</b></span><b class="a">t</b></b>{:else}{#if on}<em class="b">t</em><span>t</span>{:else}<div class="a"><b class="b">t</b><div>t</div></div><em class="c a">t</em>{/if}{/if}<i class="probe"></i>

<style>
	section.c div.b {
		border-top-style: dotted;
	}
	em#y, div + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
