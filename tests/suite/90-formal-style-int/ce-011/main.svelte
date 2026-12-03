<script>
	let on = $state(true);
	let off = $state(false);
</script>

<x-el><i class="b" slot="y">t</i><section>t</section></x-el><i class="b">t</i><div><section><x-el>t<p slot="x">t</p></x-el><div class="b">t</div></section><i>t</i><span class="b">t</span></div>{#if on}<x-el>{#if on}t<div class="b">t</div>{/if}<section><span class="b" slot="x">t</span>tt</section>t<span>t</span></x-el><p>t</p>{:else}<x-el><div slot="x">t</div><p slot="x">t</p><div slot="x"><div class="a">t</div><i slot="x">t</i>t</div></x-el>{/if}<i class="probe"></i>

<style>
	section + i + span {
		border-top-style: dotted;
	}
	i + .b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
