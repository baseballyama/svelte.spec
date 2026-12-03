<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<em class="c a" id="x"><em>t</em></em>{/key}<section><section class="b c">t</section>{#key on}<b class="b">t</b>{/key}{#key on}<p>t</p>{/key}</section><em class="b"><em><span>t</span><span>t</span><em class="b">t</em></em><em class="c a"><b>t</b></em><span class="c">t</span></em><i class="probe"></i>

<style>
	.b > section#x:not(em #y, .c) {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
