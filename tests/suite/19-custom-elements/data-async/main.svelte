<script>
	class AsyncElement extends HTMLElement {
		set foo(foo) {
			this._foo = foo;
			this.render();
		}

		set bar(bar) {
			this._bar = bar;
			this.render();
		}

		connectedCallback() {
			this.render();
		}

		render() {
			this.innerHTML = 'Hello ' + this._foo + this._bar + '!';
		}
	}

	if (!customElements.get('ce-t-data-async')) {
		customElements.define('ce-t-data-async', AsyncElement);
	}

	const foo = $derived(await 'foo');
</script>

<ce-t-data-async {foo} bar={await 'bar'}></ce-t-data-async>
