<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p><span class="c"><span class="a c">t</span><b>t</b><em>t</em></span>{#if on}<b>t</b>{:else}<em id="x">t</em><span>t</span>{/if}{#if off}<em class="a b">t</em><b class="b c">t</b>{:else}<em>t</em><em class="c">t</em>{/if}</p><em><em><span>t</span></em><span class="b a" id="x"><b id="x">t</b><b>t</b></span></em><i class="probe"></i>

<style>
	*#x + section.c {
		border-top-style: dotted;
	}
	section ~ #x, div#y + b#x {
		border-right-style: dotted;
	}
	#y + #x, #y {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
