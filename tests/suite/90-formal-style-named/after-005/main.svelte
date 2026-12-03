<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><i>t</i><Child>{#if on}{#if off}t<p class="a">t</p>{:else}<p class="c">t</p>{/if}{:else}{#if on}<div>t</div><i class="a">t</i>{/if}{/if}<b slot="x">t</b></Child><section><p class="a">t</p>t</section><i class="probe"></i>

<style>
	span ~ p {
		border-top-style: dotted;
	}
	span + i ~ b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
