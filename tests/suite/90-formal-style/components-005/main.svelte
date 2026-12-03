<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#if off}<p><em class="c">t</em></p>{:else}<span class="b a"><b>t</b><span class="b">t</span></span><p><em class="b">t</em></p>{/if}<span class="b"><b><b>t</b><em class="b">t</em></b><b class="a"><em>t</em><em class="c">t</em></b><em>t</em></span>{/if}<div class="c b"><section class="a"><p><span>t</span><span class="a c">t</span></p><section id="y"><section>t</section><em>t</em><p class="b c">t</p></section></section>{#key on}{#each [1,2] as _}<p>t</p><section class="c" id="x">t</section>{/each}<Child><b>t</b></Child>{/key}<span class="a"><b>t</b><b class="b" id="x">t</b></span></div><i class="probe"></i>

<style>
	.a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
