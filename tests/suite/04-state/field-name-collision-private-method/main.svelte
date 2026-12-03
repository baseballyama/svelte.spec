<script>
	class Repo {
		tree = $state('a');
		async #tree() {
			return 'method';
		}
		callTree() {
			return this.#tree();
		}
	}

	const repo = new Repo();
	let fromMethod = $state('');
</script>

<button onclick={async () => (fromMethod = await repo.callTree())}>call</button>
<button onclick={() => (repo.tree += 'b')}>set</button>
<p>{repo.tree} {fromMethod}</p>
