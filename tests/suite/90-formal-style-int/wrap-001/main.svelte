<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span>{#each [1,2] as _}{#each [1] as _}<section>t</section>{/each}<section>{#if on}<i class="b">t</i>t{/if}</section>{:else}t{/each}t<Child><div class="a">t</div><i class="b">t</i><section>t</section><b slot="x">t</b></Child><i class="probe"></i>

<style>
	section ~ section {
		border-top-style: dotted;
	}
	section + section + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
