<script>
	class Base extends HTMLElement {
		constructor() {
			super();
			this._obj = null;
			this._text = null;
		}

		set text(text) {
			this._text = text;
			this.render();
		}

		set camelCase(obj) {
			this._obj = obj;
			this.render();
		}

		connectedCallback() {
			this.render();
		}

		render() {
			this.innerHTML = 'Hello ' + this._obj?.text + this._text;
		}
	}

	class Extended extends Base {}

	if (!customElements.get('ce-t-setter-inherited')) {
		customElements.define('ce-t-setter-inherited', Extended);
	}
</script>

<ce-t-setter-inherited camelCase={{ text: 'World' }} text="!" />
