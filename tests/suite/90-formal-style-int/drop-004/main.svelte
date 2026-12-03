<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="b">t</p><Child>{#if off}<p>t</p>{/if}{#each [1,2] as _}t{/each}<b slot="x">t</b></Child><Child><span>t</span><b slot="x">t</b></Child><i class="probe"></i>

<style>
	.b + span ~ p {
		border-top-style: dotted;
	}
	span + .a ~ span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
