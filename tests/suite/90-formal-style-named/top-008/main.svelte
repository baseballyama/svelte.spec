<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c"><Child>{#if off}tt{:else}<span class="c">t</span>t{/if}<b slot="x">t</b><span class="a">t</span>{#if on}<p class="c">t</p><div>t</div>{/if}</Child></section><div>t</div><i class="probe"></i>

<style>
	section + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
