<script>
	class Todo {
		text = $state('draft');

		reset = () => {
			this.text = '';
		};

		clear() {
			this.text = 'cleared';
		}

		check() {
			console.log(this === todo);
		}
	}

	const todo = new Todo();
</script>

<button onclick={todo.reset}>reset</button>
<button onclick={() => todo.clear()}>clear</button>
<button onclick={todo.check}>check</button>
<p>[{todo.text}]</p>
