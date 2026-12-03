<script>
	let on = $state(true);
	let off = $state(false);
</script>

<x-el><p>t</p><i slot="x">t</i>{#each [1,2] as _}<div slot="x"><div class="a" slot="x">t</div><p>t</p><p slot="y">t</p></div><section>t<span class="b" slot="x">t</span></section>{/each}<span class="a">t</span></x-el>t<i class="probe"></i>

<style>
	p ~ p {
		border-top-style: dotted;
	}
	div + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
