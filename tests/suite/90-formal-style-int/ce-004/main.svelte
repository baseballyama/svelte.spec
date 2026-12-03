<script>
	let on = $state(true);
	let off = $state(false);
</script>

<x-el>{#if on}{#if on}<p>t</p>{/if}{/if}<p slot="x">t</p></x-el><p class="b">t</p><i class="probe"></i>

<style>
	x-el + p {
		border-top-style: dotted;
	}
	p + .b + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
