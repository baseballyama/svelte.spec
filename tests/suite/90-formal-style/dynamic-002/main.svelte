<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c">{#if off}<div class:b={on}>t</div>{:else}<div class="c a">t</div><div class="a b" class:c={off} id="x">t</div>{/if}</div><section class="c" class:b={off} id="x"><b class={on ? 'a' : 'b'}>t</b></section><section class:b={on} id="x">t</section><i class="probe"></i>

<style>
	p.b {
		border-top-style: dotted;
	}
	* {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
