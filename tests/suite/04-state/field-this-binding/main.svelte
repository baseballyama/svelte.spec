<script>
	class Todo {
		text = $state('draft');

		reset = () => {
			this.text = '';
		};

		clear() {
			this.text = 'cleared';
		}
	}

	const todo = new Todo();
</script>

<button onclick={todo.reset}>reset</button>
<button onclick={() => todo.clear()}>clear</button>
<p>[{todo.text}]</p>
