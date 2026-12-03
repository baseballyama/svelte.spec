<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t<section>t</section><div class="b">t<Child><span class="b">t</span>{#if on}<span>t</span>t{:else}<i class="a">t</i><span class="a">t</span>{/if}<p>t</p><b slot="x">t</b></Child></div><i class="probe"></i>

<style>
	section + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
