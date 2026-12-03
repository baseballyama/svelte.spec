<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em id="x"><em class="a c"><b class="a" class:a={off}>t</b><b class={off ? 'b' : 'c'}>t</b><b class={on ? 'c' : 'a'}>t</b></em></em><span><em class:a={off}><b class={on ? 'c' : 'a'}>t</b><span class={on ? 'c' : 'a'} id="y">t</span></em></span><i class="probe"></i>

<style>
	* {
		border-top-style: dotted;
	}
	#x {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
