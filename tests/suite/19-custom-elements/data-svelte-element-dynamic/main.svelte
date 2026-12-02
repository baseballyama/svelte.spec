<script>
	class NamedElement extends HTMLElement {
		constructor() {
			super();
			this._name = null;
		}

		set name(name) {
			this._name = name;
			this.render();
		}

		connectedCallback() {
			this.render();
		}

		render() {
			this.innerHTML = 'Hello ' + this._name + '!';
		}
	}

	if (!customElements.get('ce-t-dynamic-named')) {
		customElements.define('ce-t-dynamic-named', NamedElement);
	}

	let tag = $state('ce-t-dynamic-named');
	let name = $state(null);
</script>

<button class="undef" onclick={() => (name = undefined)}>undefined</button>
<button class="foo" onclick={() => (name = 'foo')}>foo</button>
<button class="null-tag" onclick={() => (tag = null)}>null tag</button>
<button class="div" onclick={() => (tag = 'div')}>div</button>
<button class="ce" onclick={() => (tag = 'ce-t-dynamic-named')}>ce</button>
<section>
	<svelte:element this={tag} {name} id="a" />
	<ce-t-dynamic-named {name} id="b"></ce-t-dynamic-named>
</section>
