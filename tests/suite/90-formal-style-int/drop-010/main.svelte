<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><i class="b">t</i><Child><i class="b">t</i>{#if on}<section class="a">t</section><span>t</span>{:else}<span>t</span><i>t</i>{/if}t<b slot="x">t</b></Child>{#if on}{#if off}{#if off}<span>t</span>{:else}tt{/if}{:else}<p>t</p>{/if}<i>t</i>{:else}t<i class="a">t</i>{/if}<i class="probe"></i>

<style>
	span ~ i {
		border-top-style: dotted;
	}
	span + .b + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
