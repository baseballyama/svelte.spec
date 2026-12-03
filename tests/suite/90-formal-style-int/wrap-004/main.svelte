<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">t</p><Child>{#if on}{#if on}t<div>t</div>{:else}t{/if}{:else}t{/if}{#if on}{#each [1,2] as _}<section class="b">t</section>{/each}<section>tt</section>{/if}t<b slot="x">t</b></Child><i class="probe"></i>

<style>
	section + section + section {
		border-top-style: dotted;
	}
	.a + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
