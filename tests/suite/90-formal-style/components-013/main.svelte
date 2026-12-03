<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><div class="b">t</div><p id="y"><span class="b"><b>t</b><span>t</span><span>t</span></span><b>t</b><span class="b"><span>t</span><span>t</span><b>t</b></span></p></Child><section class="b c" id="y"><span><span class="b c"><span>t</span></span><em class="a"><b class="c a">t</b><span id="y">t</span><b class="c">t</b></em><span><b class="b">t</b><b>t</b><span class="b c">t</span></span></span></section>{#if on}<section class="b"><span class="c"><em>t</em></span><Child><section class="b">t</section></Child><p class="c"><b class="b">t</b><b>t</b><em class="a">t</em></p></section><div>t</div>{:else}<em><b class="b">t</b></em><section class="c"><b class="c" id="x">t</b></section>{/if}<i class="probe"></i>

<style>
	div + .b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
