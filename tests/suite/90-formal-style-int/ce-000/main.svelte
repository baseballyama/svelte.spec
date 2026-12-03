<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section>t</section>{#if on}t{:else}<x-el>t<i slot="y">t</i>{#if off}<p class="b" slot="y">t</p><i class="b">t</i>{:else}t{/if}</x-el>t{/if}<x-el>{#each [1,2] as _}t{/each}ttt</x-el><i class="probe"></i>

<style>
	x-el + section ~ section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
