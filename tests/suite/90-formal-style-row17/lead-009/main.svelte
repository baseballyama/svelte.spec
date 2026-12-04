<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1] as _}{#each [1] as _}<i>t</i>{/each}{/each}t<i class="probe"></i>

<style>
	i {
		~ i {
			border-top-style: dotted;
		}
	}
	i {
		> i {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
